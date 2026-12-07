# The service is a static musl ELF. No shell, package manager, network stack
# configuration, credentials, or diagnostic agent is added to the measured image.
FROM scratch
COPY service /service
COPY model.bf16 /model.bf16
COPY deployment.json /deployment.json
COPY MODEL-LICENSE /MODEL-LICENSE
USER 0:0
CMD ["/service"]
